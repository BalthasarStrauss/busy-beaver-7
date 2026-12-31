(* SBC7_16865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16865_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LC1RF_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16865_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0RD_0RE0LD_1LF1RG_1LA---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16865_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD0LD_1RA1LF_1RD1RF_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16865_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD0LD_1RA1LF_1RF1RD_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111011 d1=111111 d1a=- *)
Lemma sbc7_16865_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD0LD_1RA1LF_1RF1RF_0LA0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [1] [1] [0;1;0] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16865_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LD_0LB0RA_1RF0LA_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RD_0RB0LA_1LF0RA_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16865_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LD_0LB0RA_1RF0LA_1RG0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RD_0RB0LA_1LF0RA_1LG0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16865_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LD_0LB0RA_1RF0LD_1RG0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RD_0RB0LA_1LF0RD_1LG0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_16865_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_0LE1RG_0RF0LB_1LG0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_16865_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_0LE1RG_0RF0LB_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16865_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF0LD_1LA1LB_1RB1LF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LF0RD_1RA1RB_1LB1RF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16865_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0RE1RG_0RF0LB_0LB0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16865_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0RE1RG_0RF0LB_1LD0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16865_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0RE1RG_0RF0LE_0LB0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_16865_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RG0LD_0LE1RG_0RF0LB_1LG---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.
