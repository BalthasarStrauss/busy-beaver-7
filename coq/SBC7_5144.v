(* SBC7_5144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_00 : ~halts (TM_from_str "1RB0RC_0LC0LC_1RG1LD_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5144_01 : ~halts (TM_from_str "1RB0RC_0LC0LD_0LF1LD_0RE0LB_1RA0RD_1RG---_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_02 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LD0RB_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_03 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LD0RB_1RE0LG_1RA0RF_0RE---_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_04 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LD1LD_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_05 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LD1LD_1RE0LG_1RA0RF_0RE---_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5144_06 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5144_07 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5144_08 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE---_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5144_09 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE---_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5144_10 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE1RF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5144_11 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_0LE1LG_1LF1RC_0RE---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_0RE1RG_1RF1LC_0LE---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5144_12 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RB1LD_1RE0LG_1RA0RF_0RE---_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5144_13 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RE0LD_1LB1RG_1RF1RD_0RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5144_14 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RE1LA_1RC1LB_0RA1RF_1LG---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LE1RA_1LC1RB_0LA1LF_1RG---_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
