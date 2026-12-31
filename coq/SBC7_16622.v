(* SBC7_16622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16622_00 : ~halts (TM_from_str "1RB1RB_0RC---_1RD1LG_1RE0RD_1LF0LA_0LB0LC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16622_01 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD0RG_1LE---_1RF1RB_0RB0RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16622_02 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16622_03 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16622_04 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16622_05 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RE_0LE---_0RG1RF_1LA---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16622_06 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RF_0LE0RG_1RB0LB_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16622_07 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16622_08 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RG_0LE0RB_1RB0RF_1LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16622_09 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RG_0LE0RB_1RB1RF_1LA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16622_10 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD1RG_0LE0RB_1RB1RF_1LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16622_11 : ~halts (TM_from_str "1RB1RB_0RC0LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16622_12 : ~halts (TM_from_str "1RB1RB_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16622_13 : ~halts (TM_from_str "1RB1RB_0RC0LC_1RD1LE_1LE0LF_1RA0LD_0LG0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16622_14 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD0LG_0LE0RA_1RB1LF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD0RG_0RE0LA_1LB1RF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
