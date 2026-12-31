(* SBC7_16844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16844_00 : ~halts (TM_from_str "1RB1RD_0RC1LF_0RD0LA_1LD1LE_0LF0LG_1LB0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RF_0LD0RA_1RD1RE_0RF0RG_1RB0LF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16844_01 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD0RA_0LE---_0LF0LC_0LG0LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_02 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE---_1RB0LB_0RA0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_03 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RB_1LG0LF_0RE0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_04 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0RA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_05 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0RE1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16844_06 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RA_1LE1RG_0LA0RF_0RD0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16844_07 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RE_0LE---_1RB0LB_0RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16844_08 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RE_0LE0LE_0RG1LA_---0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_09 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RE_0LE0LE_0RG1LA_---0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16844_10 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RG_0LE---_0RA0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_11 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16844_12 : ~halts (TM_from_str "1RB1RD_0RC1LF_1RD1RF_0LE0LD_---1LA_0RG0LA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16844_13 : ~halts (TM_from_str "1RB1RD_0RC1LG_0LD1RA_0RE0LD_1LF---_1LA0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16844_14 : ~halts (TM_from_str "1RB1RD_0RC1LG_0LD1RA_0RE0LD_1LF1LC_0LA0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
