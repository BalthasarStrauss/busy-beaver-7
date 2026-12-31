(* SBC7_13665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13665_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0LE0LB_1RF1LF_1RF1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13665_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LG_0LB1LF_0LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13665_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LG_0LG1LF_0LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13665_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LG_1LD1LF_0LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13665_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_0RE0LG_1LF1LF_0LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13665_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RA_1RE0RF_1LF1LF_0LC0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_13665_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD---_1LE1RF_1LG1RA_1LA0RA_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13665_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1RD_0RE0LG_1LF1RA_0LA---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13665_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA0RF_1LE0LC_1RC0RB_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13665_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA0RF_1LE0LC_1RC0RB_1RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13665_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA0RF_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13665_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA0RF_0RG---_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13665_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA1LF_0RF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13665_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA1RF_0LF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13665_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA1RF_0LG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
