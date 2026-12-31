(* SBC7_15148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15148_00 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0LE0RF_1RB0LB_0RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15148_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RA_0RE0RF_0LB1LF_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15148_02 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15148_03 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15148_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE---_1RF0LB_0RA1LF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15148_05 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE0LF_1RB0LB_0RA1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15148_06 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE0RA_1RB0LF_0RC1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15148_07 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1LF_1RB0LB_---1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15148_08 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1LF_1RB0LB_0RC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15148_09 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15148_10 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15148_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15148_12 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15148_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15148_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0RC1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
