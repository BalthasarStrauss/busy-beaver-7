(* SBC7_16392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16392_00 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD0RA_1LE0LD_1LF1LC_0LA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_0RD0LA_1RE0RD_1RF1RC_0RA0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_01 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1RA_0RE0RF_1LF0LC_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_02 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1RA_0RE1RD_1LF0LC_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16392_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_0LD1RA_1RE0RF_1LE0LA_0RB1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_16392_04 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0RA_1RE0LD_0LA1RF_1RC0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_05 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD1RA_1RE0LA_1RD1LD_0RE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_16392_06 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD---_1RE1LF_1LE1LA_0LG0RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD---_1LE1RF_1RE1RA_0RG0LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_16392_07 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD---_1RE1LF_1LE1LD_0LG0RB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD---_1LE1RF_1RE1RD_0RG0LB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_16392_08 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0LD_1LE---_1RF1LB_0RB1LA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_09 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LA_0LF---_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_10 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LA_1LC---_0LA0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_11 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LA_1LC---_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_12 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LF_0LF---_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_13 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LF_0LF---_0LA0LG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16392_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD1RA_0RE0LG_0LF---_0LA0LG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
