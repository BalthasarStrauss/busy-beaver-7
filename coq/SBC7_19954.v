(* SBC7_19954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19954_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RB_0RE---_0RG1LF_0LA0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LB_0LE---_0LG1RF_0RA0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19954_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RB_0RE---_1LF0LD_0LA0RA_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1RD1LB_0LE---_1RF0RD_0RA0LA_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_19954_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1LD1RE_1RC1LA_0RD0RF_---0LG_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19954_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0LB_1RE0RA_1LB0LA_1LD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0RB_1LE0LA_1RB0RA_1RD0RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19954_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RD_1RE0RA_1LB0LA_1LD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD1LD_1LE0LA_1RB0RA_1RD0RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19954_05 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD0LF_1LE0LB_0RF1LC_1LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_0RD0RF_1RE0RB_0LF1RC_1RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19954_06 : ~halts (TM_from_str "1RB1LG_0RC0RA_0LD1RA_1LE0LB_1RC0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19954_07 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RD_0LE0LF_1RB1LC_0RA---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LD_0RE0RF_1LB1RC_0LA---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19954_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD0RD_0LE0LF_1RB1LC_0RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19954_09 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LE_0LE1RA_1LC0RF_1LD1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19954_10 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LE_1LC1RA_1LC0RF_0LC1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19954_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LE_1LC1RA_1LC1RF_1LC0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19954_12 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_0RE1LD_0LF1LA_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19954_13 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_0RE1LD_1LB1LA_1LC---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19954_14 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RA_0LE0LB_1RC0LF_1LE1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
