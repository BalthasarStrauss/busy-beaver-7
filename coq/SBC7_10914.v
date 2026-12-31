(* SBC7_10914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10914_00 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1LB---_1RF0LC_0LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_01 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1LB---_1RF0LC_1LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_02 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1LB---_1RF0LC_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10914_03 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10914_04 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_05 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA---_1RF0LC_0LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_06 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA---_1RF0LC_1LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_10914_07 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA0LB_1RF1LF_0RA1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10914_08 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA0RB_1RF0LB_0RD0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10914_09 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA1LE_1RF0LB_1LF0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10914_10 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA1LF_0RF0RD_0LB1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10914_11 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RA1LG_1RF0LB_1LF0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=110010 d1a=11 *)
Lemma sbc7_10914_12 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1LD_0RE0LB_1RF1LF_0RA1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;0;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_13 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1RD_0LA---_1RF0LC_0LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10914_14 : ~halts (TM_from_str "1RB1RC_0LC0RG_1LE1RD_0LA---_1RF0LC_0LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
