(* SBC7_10364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=1 *)
Lemma sbc7_10364_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RC1RD_1RE0RB_1RF0LA_0LG---_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=1 *)
Lemma sbc7_10364_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RC1RD_1RE0RB_1RF1RF_0LG---_1LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RE1LF_0LF0RA_0RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RE1RF_1RB0RA_0LA---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_10364_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_1RE1RF_1RB0RE_0LA---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA0LB_1RF0LB_1RB0RA_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA0LB_1RF0LB_1RB0RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA0LB_1RF1RA_0LE0RA_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10364_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA0LB_1RF1RA_1RB0RA_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10364_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1RE0LA_0RF1RG_0LF1RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10364_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RA_1RF1RB_0LE0LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LA_1LF1LB_0RE0RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10364_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RC_0RF1RE_1LE1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LC_0LF1LE_1RE1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10364_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RC_0RF1RE_1RB1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LC_0LF1LE_1LB1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10364_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RE_1RF1RB_0LE1LD_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LE_1LF1LB_0RE1RD_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10364_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LA_0RF1RE_1RB1RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RA_0LF1LE_1LB1LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
