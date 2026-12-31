(* SBC7_10741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111011 d1a=1111 *)
Lemma sbc7_10741_00 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA1LF_1LE0RA_1LC1LE_---0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA1RF_1RE0LA_1RC1RE_---0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10741_01 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB0RD_1RF1LE_1LB0LE_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10741_02 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB0RF_0RC1LE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10741_03 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB1LA_0RA1RE_1LF---_1RA0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_10741_04 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB1LE_0RG0LC_---1LF_1RG0LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10741_05 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB1LE_0RG0LC_---1LF_1RG0LC_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10741_06 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LB1RD_0RA1RE_1LF---_1RA0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10741_07 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LC1LA_0RA1RE_1LF---_1RA0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10741_08 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LC1RD_0RA1RE_1LF---_1RA0LG_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_10741_09 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD0RA_1RF0LE_---0LC_1RA1RG_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;1;1;1] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10741_10 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LD_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10741_11 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD0RB_0LA0LE_1LG1LF_0RC---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LD_1RD0LB_0RA0RE_1RG1RF_0LC---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10741_12 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LD1RF_0RE0LD_1LF1RA_0LG---_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10741_13 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD---_0LE1RF_0LB1LE_0RA0RG_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10741_14 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD---_0LE1RF_0LB1LE_0RA0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
