(* SBC7_4299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4299_00 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE0RD_0RE---_1LA0RF_1RC0LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4299_01 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RE1RD_0RB---_0LF0RA_1RC1LA_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_02 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0LD_0LE0RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_03 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0LD_0LE0RA_0RB1RG_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4299_04 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0LD_1LE0RE_0RB0LG_1RD---_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_05 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF0RD_0LE0RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4299_06 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0LA_1LF0RC_1LA1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LF1RD_0RE0RA_1RF0LC_1RA1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4299_07 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0LA_1LF0RC_1LA1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LF_1LF1RD_0RE0RA_1RF0LC_1RA1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_08 : ~halts (TM_from_str "1RB0LG_0LC0RF_1RF1LD_0LE0RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_09 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LA1RD_0RE---_1RF---_1LA0LC_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RA1LD_0LE---_1LF---_1RA0RC_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_10 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LA1RD_0RE---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RA1LD_0LE---_1LF0LA_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_11 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LA1RD_0RE---_1RF0RE_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RA1LD_0LE---_1LF0LE_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4299_12 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LA1RD_1LC0RE_1RF---_1LA0LC_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RA1LD_1RC0LE_1LF---_1RA0RC_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_4299_13 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LC0RD_0RE---_0LF1LA_1LA0LD_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RC0LD_0LE---_0RF1RA_1RA0RD_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4299_14 : ~halts (TM_from_str "1RB0LG_0LC0RG_0LC0RD_0RE---_0LF1LA_1LA0LF_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LG_0RC0LD_0LE---_0RF1RA_1RA0RF_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
