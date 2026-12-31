(* SBC7_12936.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12936) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_00 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RA_0LE1RD_0LA1LE_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_01 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD1RG_1LE1LG_1RA0RB_1LC---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LA0RG_0RE1RF_0RD0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_0LF1RD_0RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12936_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0LB_0LG0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12936_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF0RD_0LG0RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA0RA_0RF1RD_0LA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA0RE_0RF0RC_1RA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1LD_1LC0RF_1RA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA1LG_0RF1RB_0LC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12936_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0RC_1LE1RB_---0LF_0LA1RC_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12936_11 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RG_1RE1RF_0LF---_0LA1LF_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LG_1LE1LF_0RF---_0RA1RF_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12936_12 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_13 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RG_0LE---_1LF0LC_1RC0RA_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12936_14 : ~halts (TM_from_str "1RB0LB_0RC0RD_0LD0RG_1LB0LE_0LF0RE_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LD_0RD0LG_1RB0RE_0RF0LE_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
