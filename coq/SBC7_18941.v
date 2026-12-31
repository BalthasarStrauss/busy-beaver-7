(* SBC7_18941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE0LF_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE0RG_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE0RG_1LB1RC_0RE1LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE1RG_1LB1RC_0RE1LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF1RD_0LE---_0RF0LF_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18941_05 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LA0RD_1LE---_0LF1RA_0RG1LB_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18941_06 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LA1RC_1LE---_0LF1RA_0RG1LB_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18941_07 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LA1RC_1LE---_0LF1RA_0RG1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_08 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RF0LD_0RE1LB_1LB1RC_1LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18941_09 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RC_---1LB_1RF0LG_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_10 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RD_0RE0LF_1LC0RC_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA1LD_0LE0RF_1RC0LC_1RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_11 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LA1RD_0RE0LF_1LC0RC_1LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_1RA1LD_0LE0RF_1RC0LC_1RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18941_12 : ~halts (TM_from_str "1RB0RD_0LC0RE_1LG0RD_1LE---_0LF1RA_0RG1LB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18941_13 : ~halts (TM_from_str "1RB0RD_0LC0RF_0RE0LD_1RE1LB_1LA0RG_0LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_18941_14 : ~halts (TM_from_str "1RB0RD_0LC0RF_0RG1LD_1RA0LE_0LA1LA_1LF1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LF_0LG1RD_1LA0RE_0RA1RA_1RF1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A A [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
