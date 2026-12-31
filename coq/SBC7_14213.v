(* SBC7_14213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14213_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1LD_1RE---_1LA0LF_0RB1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14213_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1LD_1RE---_1LA0LF_1LA1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14213_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1LD_1RE---_1LA0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14213_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1LD_1RE---_1LE0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14213_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1LD_1RE---_1LG0LF_1LA1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14213_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1RB_1LE1RC_0LA---_0RD1RE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14213_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1RB_1RE---_1LA0LF_0RB1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14213_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1RB_1RE---_1LA0RF_0RB1RC_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14213_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RG1RB_1RE---_1LA0RG_1LA1RC_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14213_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RE1LD_0LB0RA_1LG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LE1RD_0RB0LA_1RG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14213_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RE0RA_0LD1LB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_1LE0LA_0RD1RB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14213_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE0RD_0RA0LC_1LG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE0LD_0LA0RC_1RG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14213_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14213_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14213_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0LE1RD_0RB0RA_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0RE1LD_0LB0LA_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
