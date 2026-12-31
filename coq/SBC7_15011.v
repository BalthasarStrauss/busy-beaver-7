(* SBC7_15011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_00 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE1LA_0LA1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_01 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LA_0RE1LA_0LA1RC_1RG0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_02 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0RG_0RE1LA_1LF1RC_0LC0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_03 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD1LF_0RE0RG_0LA1RC_0RD1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15011_04 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD1LF_0RE0RG_1LC0LE_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD1RF_0LE0LG_1RC0RE_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_05 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD1RE_0RE1LA_0LA1RC_0LE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_06 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD1RE_0RE1LG_0LA1RC_0LE0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15011_07 : ~halts (TM_from_str "1RB0RF_1LB0RC_0RC1LD_1LE---_1RA0LG_1LG1RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_0LC1RD_1RE---_1LA0RG_1RG1LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_08 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0RD_1LA0LA_1LA1RF_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0LD_1RA0RA_1RA1LF_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_09 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1RD_0RE0RG_1LA0RF_0RC0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15011_10 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE1RD_0RE1RG_1LA0RF_0RC0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15011_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LE_1RA1LG_0LA0RD_1LE1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RE_1LA1RG_0RA0LD_1RE1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15011_12 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_0LE1RA_1RF---_1LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_0RE1LA_1LF---_1RG1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15011_13 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_1LE1LE_0RF---_1LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_1RE1RE_0LF---_1RG1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15011_14 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LG_1LE1RA_0RF---_1LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RG_1RE1LA_0LF---_1RG1LA_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
