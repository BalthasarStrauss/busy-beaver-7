(* SBC7_14552.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14552) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14552_00 : ~halts (TM_from_str "1RB0RB_0RC0LB_0LD1RE_0LE---_0RA1LF_1LG0LA_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RB_0RD1LE_0RE---_0LA1RF_1RG0RA_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14552_01 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RE_0LE---_0RG0RF_1LA---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_02 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RE_0LE1RB_0RF1LD_0LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_03 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RF_0LE1RG_1RB0LB_0RD0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_04 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RF_0LE1RG_1RB0LB_0RD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_05 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RG_0LE1RF_0RF0LB_0LA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_06 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RG_0LE1RF_0RF0LB_0LA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_07 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RG_0LE1RF_0RF0LB_0LA---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14552_08 : ~halts (TM_from_str "1RB0RB_0RC0LC_0LD1LC_1RE1LF_0RF0LA_1LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC0RC_0RD1RC_1LE1RF_0LF0RA_1RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_09 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE---_0RG1LF_0LE0RB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_10 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RF1RC_0LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_11 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RG1RF_1LA---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14552_12 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0LE0RB_0RG1RF_1LD---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14552_13 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RE_0RE---_0RG1LF_0LE0RB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14552_14 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
