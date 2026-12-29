(* SBC7_2787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_00 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1LA---_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_01 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1LF1RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RD---_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RG---_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RG---_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RG---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RG---_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF0LG_1RG---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_08 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_0RB1RC_1RF1LF_1LA0RG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2787_09 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RG0RD_0RB0LE_0RF---_1RC1LA_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2787_10 : ~halts (TM_from_str "1RB0LD_1LC1RC_---0RD_0LA1RE_1RF0LF_1LG0RA_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2787_11 : ~halts (TM_from_str "1RB0LD_1LC1RC_---1LD_1LE1LF_0RD0RA_1LA1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_---1RD_1RE1RF_0LD0LA_1RA1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2787_12 : ~halts (TM_from_str "1RB0LD_1LC1RC_---1LD_1LE1LF_1LA0RA_1LA1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_---1RD_1RE1RF_1RA0LA_1RA1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_2787_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LE0RD_1LF1RE_1LA0RA_0LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RE0LD_1RF1LE_1RA0LA_0RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_2787_14 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LG1LD_1LE0RA_1RA0LF_0RB---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RG1RD_1RE0LA_1LA0RF_0LB---_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
