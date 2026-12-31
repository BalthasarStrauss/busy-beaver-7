(* SBC7_14348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14348_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LF_1LD1RE_---1LF_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RF_1RD1LE_---1RF_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14348_01 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LF_1LE---_1LD0LA_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RF_1RE---_1RD0RA_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14348_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LF_1LE---_1LE0LA_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RF_1RE---_1RE0RA_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14348_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LG_1LE---_1LD1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RG_1RE---_1RD1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14348_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD0LG_1LE---_1LE1RF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD0RG_1RE---_1RE1LF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14348_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LA_1RE1LC_0RA0RF_1RC---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RA_1LE1RC_0LA0LF_1LC---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14348_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LF_1LE0LG_0LD0LA_0RB---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RF_1RE0RG_0RD0RA_0LB---_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14348_07 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0LF_1LE1LG_0LD0LA_0RB---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0RF_1RE1RG_0RD0RA_0LB---_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_14348_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE0LE_1RA0LF_0RD1LE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14348_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE1RF_1RB1LC_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_0RE1LF_1LB1RC_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101011 d1a=- *)
Lemma sbc7_14348_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_1LE---_0LA0LD_1RF1RG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_1RE---_0RA0RD_1LF1LG_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_14348_11 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD---_1LE1RE_1RA1LF_1LA0RB_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [1] [1] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_14348_12 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_0LE1LD_0RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_0RE1RD_0LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14348_13 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LD1LE_1LF---_0RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_1RD1RE_1RF---_0LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14348_14 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LD1LE_1LF---_1RB0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0RA_1RD1RE_1RF---_1LB0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
