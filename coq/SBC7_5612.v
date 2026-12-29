(* SBC7_5612.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5612) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5612_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1RD_1RD1LE_1LG1RF_0RB0RE_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5612_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE0RA_1LC1RF_0LF---_1RA0LG_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5612_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE0RA_1LC1RF_0LF---_1RA0LG_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5612_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE0RA_1LC1RF_0LF---_1RA0LG_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_5612_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE0RD_1LC1RE_0LF1RG_1RA1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_5612_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LE1RA_1LC0RE_1RA0LF_0LD1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_5612_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LF0RA_0LE1RG_0RB1LC_0LG---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5612_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE0LE_1RC1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE0RE_1LC1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5612_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE0LF_1RC1LG_1RC---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE0RF_1LC1RG_1LC---_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5612_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LA_1RC1LF_0LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RA_1LC1RF_0RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5612_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE1LF_1RC1LG_1RB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE1RF_1LC1RG_1LB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5612_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RB0LD_1LE1LF_1RC1LG_1RB---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LB0RD_1RE1RF_1LC1RG_1LB---_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5612_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RB0LD_1LE1LG_1RF1LF_0LC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LB0RD_1RE1RG_1LF1RF_0RC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5612_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RD0LB_1RA0LE_0LF0LF_1LD0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5612_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RE0LD_1LE1LA_1RC1LF_0LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LE0RD_1RE1RA_1LC1RF_0RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
