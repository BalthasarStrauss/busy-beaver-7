(* SBC7_15728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15728_00 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0RC0RD_---0RG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15728_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0RC0RG_0RE1LF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15728_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RF_0RC1RG_0RE1LF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15728_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LF---_0LD0RB_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15728_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA1RG_0LF---_0LD0RB_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15728_05 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD0LC_0LE1LF_1LA0RB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD0RC_0RE1RF_1RA0LB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15728_06 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD1RA_0RE1RG_1LF0LD_0LA---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15728_07 : ~halts (TM_from_str "1RB1LD_0RC0RF_0LD1RB_0RE0LF_1LF0RC_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0RD1LB_0LE0RF_1RF0LC_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15728_08 : ~halts (TM_from_str "1RB1LD_0RC0RF_0RD0RF_0LE0LG_1LA0LC_1RC0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_0LD0LF_0RE0RG_1RA0RC_1LC0LD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_09 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LF_0RG---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RF_0LG---_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_10 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LF_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RF_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_11 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LF_0RG---_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RF_0LG---_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_12 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LG_0RF1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RG_0LF1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_13 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA0LG_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA0RG_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15728_14 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_0LE0LA_1LA1LG_0RG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_0RE0RA_1RA1RG_0LG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
