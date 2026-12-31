(* SBC7_10148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_10148_00 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LA0RC_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_1RA0LC_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_01 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LA0RD_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_1RA0LD_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_02 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LA1LE_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_1RA1RE_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_03 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LA1LE_0RF0LF_1LB0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_1RA1RE_0LF0RF_1RB0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA0RD_1LA1RB_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA0LD_1RA1LB_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_05 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA1RD_0RE0LB_0RF0LF_1LB1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA1LD_0LE0RB_0LF0RF_1RB1LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10148_06 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA1RD_0RE1LF_0RF0LF_1LB0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA1LD_0LE1RF_0LF0RF_1RB0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10148_07 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LA1RD_1LB---_1LC1RF_0RE1RC_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LE_0RA1LD_1RB---_1RC1LF_0LE1LC_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10148_08 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LE0RD_0RB1LA_1RC1RF_1LA---_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10148_09 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LE0RD_0RB1RB_1RD1RF_1LA---_0RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10148_10 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RA1RD_1LE1RC_1RF0LD_0LF1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10148_11 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RA1RD_1LE1RC_1RF0LD_1RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10148_12 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10148_13 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RG0RD_0RE---_1RF0RB_1LA1RC_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_10148_14 : ~halts (TM_from_str "1RB1LG_0LC0RE_0RG0RD_0RE---_1RF0RB_1LA1RC_0LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
