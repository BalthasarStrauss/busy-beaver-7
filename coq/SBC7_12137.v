(* SBC7_12137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12137_00 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD1LC_1LE1LF_0LE0LA_1RA0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12137_01 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD---_0LF0RE_0RG0LC_1RG1RC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12137_02 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_0RB0LE_1LD1RF_0LD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12137_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_1LE0LD_0LF1LG_1RB0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LA_1RE0RD_0RF1RG_1LB0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_12137_04 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1RA_1LE0RB_1LC0LE_1LB---_0LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12137_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD---_1LE1LD_1RB0LB_0LB1RG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD---_1RE1RD_1LB0RB_0RB1LG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12137_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD---_1LE1LD_1RB0LB_1LF1RG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD---_1RE1RD_1LB0RB_1RF1LG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12137_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD---_1LE1LD_1RB0LB_1RG0LD_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_0RD---_1RE1RD_1LB0RB_1LG0RD_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12137_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA0RE_0LF---_1LG0LD_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12137_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA0RE_0LF---_1LG0LD_1LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12137_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_0LA0LF_1LC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12137_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1LC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12137_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12137_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12137_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1LC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
