(* SBC7_14519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF0LD_1LE---_0LF0RG_1LG0RF_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14519_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LG1RD_0RE0LD_1RF---_1LF0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14519_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LG1RD_0RE0LD_1RF---_1LF0LB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_0LF1LG_1LC0RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_0LF1LG_1LC0RC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_0LF1LG_1LC0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_0LF1RG_1LC0RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_0LF1RG_1LC0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_1LF1LG_0RF0LB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_1LF1RG_0RF0LB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14519_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_1LB1RG_0RG0LF_0LE---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_1LE---_0LF1LG_1LC0RB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_1LE---_0LF1LG_1LC0RF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14519_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_1LE---_1LF1LG_0RF0LB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
