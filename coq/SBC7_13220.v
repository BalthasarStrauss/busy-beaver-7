(* SBC7_13220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD1RD_0LG---_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_01 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA0RB_0RD1RF_0LG---_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_02 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA1LG_1RB0RD_0LC0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_03 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LA1RF_0RD0RF_0LG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13220_04 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD1RE_0LE1RA_0RG0RF_0LC---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13220_05 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1LF_1LE---_1RF1LD_0LG0LC_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD1RF_1RE---_1LF1RD_0RG0RC_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_06 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RA_0RE0RB_1LF0LE_0LA0RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD1RA_1RE0RF_1LF---_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LE_0LA0LE_0RF1RE_1RA0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13220_09 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD0LE_0LA0RE_0RF0RE_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13220_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA0RE_0RF0RE_1RA1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13220_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_0LA1RC_0RF0RE_1LB1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13220_12 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RD_1LE0LB_0LA0LF_1LA---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1LD_1RE0RB_0RA0RF_1RA---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13220_13 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RE_1RF0LA_1LD0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13220_14 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1RE_0LA0RF_0RD0LG_0RC---_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
