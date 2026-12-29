(* SBC7_4999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_4999_00 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LE0RD_0RA1RE_0LF1RD_1RA1LC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4999_01 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LE1RD_---1RE_1RF1LB_0RB1LA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RE1LD_---1LE_1LF1RB_0LB1RA_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4999_02 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LE1RD_0LE0LD_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RE1LD_0RE0RD_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4999_03 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LF1RD_1LA0LE_0RB0LC_1RE1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_0RF1LD_1RA0RE_0LB0RC_1LE1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4999_04 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LF0RD_0RE1RD_1LE1LB_1RC---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1RF0LD_0LE1LD_1RE1RB_1LC---_1RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_05 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB0LF_1RA0RF_0RE---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB0LF_1RA0RF_0RE---_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_07 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB0LF_1RA0RF_0RE1RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_08 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB1RA_1RA0RF_0RE---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_09 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB1RA_1RA0RF_0RE---_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4999_10 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_0LB1RA_1RA0RF_0RE1RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4999_11 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4999_12 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF0LD_1LE0RC_0LC0LE_0RA0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LF0RD_1RE0LC_0RC0RE_0LA0RD_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4999_13 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF1LD_0LE0LB_1LC1LB_---0RA_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LF1RD_0RE0RB_1RC1RB_---0LA_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4999_14 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RF1LD_0LE0LB_1LC1LE_---0RA_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0RG_1LF1RD_0RE0RB_1RC1RE_---0LA_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
