(* SBC7_12877.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12877) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12877_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RC_1LE1RB_---0LF_0LA1RC_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12877_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RC_1LE1RB_---0LF_0LA1RC_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12877_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RC_1LE1RB_---0LF_0LA1RF_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12877_03 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12877_04 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0LD_1RE0LB_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_05 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0RD_0LE1LA_1LA0RF_1RG0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0LD_0RE1RA_1RA0LF_1LG0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_06 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD0RG_1LB0LE_0LF1LA_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD0LG_1RB0RE_0RF1RA_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_07 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD---_1LE0RG_0LG0LF_0LA0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_08 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD---_1LE0RG_0LG0LF_1RE0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_09 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD1LE_1LE0RG_0LF0RC_0LA---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_10 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0LE_0LF1RF_0RG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_11 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA0LF_0LF---_0RG1RF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1LD_0LF---_1LG0RB_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12877_13 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_0LA1RC_0LF0RG_1LE1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12877_14 : ~halts (TM_from_str "1RB0LB_0RC0RE_1RD---_0LB0RG_1LF0RC_0LG1LB_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
