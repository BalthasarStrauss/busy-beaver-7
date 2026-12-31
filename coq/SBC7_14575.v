(* SBC7_14575.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14575) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14575_00 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1RA_0RG1RE_0LF---_0RB0LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14575_01 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LD1RA_1RF0LE_0RB1LC_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14575_02 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LE0RD_0LC1RE_0LF1RG_1RA1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14575_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LF1LD_1RA1LE_1RF1LE_---0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14575_04 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LF1LD_1RA1LE_1RF1RC_---0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14575_05 : ~halts (TM_from_str "1RB0RB_1LC1RD_0RB0LD_0RE1LE_0LF0LG_1RA---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_06 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LA_1RG1RC_0LF0RA_0LA1LF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LD_1RE1RA_1LG1LC_0RF0LA_0RA1RF_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_07 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LA_1RG1RC_0LF0RA_0LA1LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LD_1RE1RA_1LG1LC_0RF0LA_0RA1RF_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14575_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_---0LD_1RA1LG_0RF0LB_0LD0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_10 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_12 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_13 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14575_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_1LA0LF_0RC0RB_0LA1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_1RA0RF_0LC0LB_0RA1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
