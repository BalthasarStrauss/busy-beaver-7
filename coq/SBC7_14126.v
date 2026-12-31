(* SBC7_14126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14126_00 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD1RC_1LE1RA_0LA---_0RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14126_01 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD1RC_1LE1RA_0LA0LC_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14126_02 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD1RC_1LE1RG_0LA---_0RD0LC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_03 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RE1LD_0LC0RA_1LA0RG_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_04 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RF0RD_0LE0LD_1LA---_1LC0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_0LF0LD_0RE0RD_1RA---_1RC0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_05 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0LD_0LE---_1LB0RD_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RA0RD_0RE---_1RB0LD_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14126_06 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0LD_0RE---_0LC1LA_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RA0RD_0LE---_0RC1RA_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14126_07 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0RD_0RE---_1LB1RG_0LA0RC_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F G C [0] [1] [1;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14126_08 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0RD_1RE0LF_1LE1LF_1LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RA0LD_1LE0RF_1RE1RF_1RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14126_09 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LA0RD_1RE1LG_1LE1LF_1LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RA0LD_1LE1RG_1RE1RF_1RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14126_10 : ~halts (TM_from_str "1RB0LF_0LC0RF_1LF0RD_1RE0LC_1LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LF_1RF0LD_1LE0RC_1RF0LG_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_11 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RE0RD_0RB1LA_0LD0LF_1RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_12 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RF0LD_0RE0LF_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_13 : ~halts (TM_from_str "1RB0LF_0LC0RF_1RF1RD_1LE1RG_0LG0RA_0RD---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14126_14 : ~halts (TM_from_str "1RB0LF_0LC0RG_---1RD_1RE0LF_1LC0RA_1LD1RF_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
