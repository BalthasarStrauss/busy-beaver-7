(* SBC7_15638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15638_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RD_1LA0RE_0LC0RC_1RA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LD_1RA0LE_0RC0LC_1LA0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15638_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RD_1LA0RE_0LC0RC_1RA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LD_1RA0LE_0RC0LC_1LA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15638_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RD_1LA0RE_0LC0RG_1RA1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LD_1RA0LE_0RC0LG_1LA1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15638_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LD0RD_1LA0RE_0LC0RG_1RA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RD0LD_1RA0LE_0RC0LG_1LA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15638_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_1LE---_1LA0LG_1RG0RC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_0RE0RD_1RE---_1RA0RG_1LG0LC_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15638_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD0LD_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15638_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD0LD_0RE0LA_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD1RD_0RB0LE_1LA1RC_0RG---_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD1RD_0RB0LE_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD1RD_0RB0LE_1LA1RC_1RG---_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RD1RD_0RB0LE_1LA1RC_1RG---_1LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_0RG---_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1LG---_0RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_13 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_0LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15638_14 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
