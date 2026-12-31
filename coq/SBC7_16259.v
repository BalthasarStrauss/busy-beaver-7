(* SBC7_16259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16259_00 : ~halts (TM_from_str "1RB1LE_1LC0LE_---0LD_1RA1LF_0LG0RD_0LB1RE_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RE_---0RD_1LA1RF_0RG0LD_0RB1LE_1LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_01 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LA0LD_1RA0RG_0LD0RF_1RD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_02 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LD0LD_1RA0LA_0RB0RF_1RD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_03 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LD0LD_1RA0LG_---0RF_1RD0RA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16259_04 : ~halts (TM_from_str "1RB1LE_1LC0LE_0LF0LD_1RA1LG_---1RF_0RD0RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_05 : ~halts (TM_from_str "1RB1LE_1LC0LE_1LC0LD_1RA0LG_---0RF_1RD0RA_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_06 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RA0LD_1RA0LA_0RD0RF_1RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_07 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RC0LD_1RA0LG_---0RF_1RD0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_08 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RG0LD_1RA0RB_---0RF_1RD0RA_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_09 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RG0LD_1RA0RB_---0RF_1RD0RG_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_16259_10 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA0RD_0RB1RD_0LF1LG_0RA1LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [0;1] [1] [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16259_11 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_---0RE_0LF0RG_0RB0LC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_---0LE_0RF0LG_0LB0RC_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_12 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_13 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16259_14 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD0LG_0RA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD0RG_0LA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
