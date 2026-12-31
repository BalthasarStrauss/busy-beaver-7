(* SBC7_14482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14482_00 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LG_1RE0LC_1LA0RF_1RC---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14482_01 : ~halts (TM_from_str "1RB0RA_0RC1RE_1LD0LG_1RE0LC_1LA0RF_1RC---_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14482_02 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD---_1LE1RE_1LA0LB_0RG0RA_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14482_03 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE0LB_1RB1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_0RD0RG_1RE0RB_1LB1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14482_04 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE0LB_1RF1LC_0LA1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_0RD0RG_1RE0RB_1LF1RC_0RA1LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14482_05 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD0LG_1LE1RG_1RA1LC_0RE0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14482_06 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD1RG_1LE1RB_1RA1LC_1LE0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14482_07 : ~halts (TM_from_str "1RB0RA_0RC1RF_0LD1RG_1LE1RB_1RA1LC_1LG0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14482_08 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LB0LD_1LE---_1RA1LC_1LE0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14482_09 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LB0LD_1LE---_1RA1LC_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14482_10 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD---_0LE0LF_1LG1RF_0RD0RG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_14482_11 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD---_1LE1RE_1RF0LE_0LG1LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD---_1RE1LE_1LF0RE_0RG1RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14482_12 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RB_0LE0LG_1RB1LC_0LF0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LB_0RE0RG_1LB1RC_0RF0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14482_13 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RC_1LE0RE_1RA0LC_0LD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_14482_14 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD1RE_1LE---_1RF0LE_0LG1LA_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LF_1RD1LE_1RE---_1LF0RE_0RG1RA_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.
