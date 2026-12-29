(* SBC7_4429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_0LD0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_0LG0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4429_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_1LD0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_1RB0RF_0RB1RD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4429_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_1RB0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LD_1RE1RA_1RG0RF_0RB1RD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_4429_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1LE0RG_1LF0RC_0LA0LE_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_1RE0LG_1RF0LC_0RA0RE_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4429_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1LE0RG_1LF0RC_1LA0LE_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_1RE0LG_1RF0LC_1RA0RE_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4429_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1RE1RA_1LF0RF_0RB1RG_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RB_1LE0RC_0LF0RA_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RA1LB_1RE0LC_0RF0LA_1RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4429_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LA1RB_1LE0RC_0LF1RA_1LB1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RA1LB_1RE0LC_0RF1LA_1RB1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4429_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1LA_0RF0RE_1LD---_1RA1RD_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [0;0] [0;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4429_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LB1LA_0RF0RE_1RD---_1RA1RD_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [0;0] [0;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4429_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LC0LD_1RE1LF_0RF0LB_0LA1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RC0RD_1LE1RF_0LF0RB_0RA1RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4429_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LC0LD_1RE1LF_0RF0LB_0LA1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_0RC0RD_1LE1RF_0LF0RB_0RA1LE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
