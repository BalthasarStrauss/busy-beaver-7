(* SBC7_15142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15142_00 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LB0LD_1LE1RF_1RA0LF_1LB1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15142_01 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD---_1LE0RE_1LA0RF_1LA0LG_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD---_1RE0LE_1RA0LF_1RA0RG_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=000100 d1=010100 d1a=01 *)
Lemma sbc7_15142_02 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LF_1LE---_1RG1RC_1LC1RB_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [1;0] [0] [0;0;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [0;1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_15142_03 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0RA_1LE1LB_1LG0LF_0LE---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0LA_1RE1RB_1RG0RF_0RE---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_15142_04 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RA_1LE---_1LG1RF_0RC0LF_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G B [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15142_05 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RB_0LE0RA_1LG0RF_0LD---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LB_0RE0LA_1RG0LF_0RD---_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15142_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15142_07 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RE_0LE1RA_1RB0LF_0RC1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15142_08 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RE_0LE1RA_1RB0LF_0RC1LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_0LE1RA_1LD0LF_0RG0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_10 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_11 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RG0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_12 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_0LE1RF_1LD0LF_1RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_13 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15142_14 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
