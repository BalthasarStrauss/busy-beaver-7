(* SBC7_3696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3696_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0LF_1LC1RC_1LA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3696_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1LE0LF_1LC1RE_1LA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3696_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RF_1RE0RA_1LF1LD_1RD0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_3696_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1LA_1LE0RD_0LF0RA_1LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1RA_1RE0LD_0RF0LA_1RA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_3696_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RB_1RE1RA_1LF1LF_0LA1LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_3696_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RB_1RE1RA_1LF1LF_0LA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_3696_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RB_1RE1RA_1LF1LF_0LA1LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3696_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RC_1LE---_1LF0LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD1LC_1RE---_1RF0RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3696_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0LD0RA_1LF1RD_1LA0LF_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0RD0LA_1RF1LD_1RA0RF_1RF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3696_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0RE0RA_1LF0LD_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0LE0LA_1RF0RD_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3696_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0RE0RA_1LF0RA_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0LE0LA_1RF0LA_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_3696_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_0RE0RA_1LF1RG_1LA0LF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_0LE0LA_1RF1LG_1RA0RF_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3696_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1LF0RA_0LF0RA_1LA1LF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_1RF0LA_0RF0LA_1RA1RF_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_3696_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1RE0RA_0LF0RA_1LA1LF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_1LE0LA_0RF0LA_1RA1RF_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3696_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LC_0LF0RA_1RD0LG_1LE1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
