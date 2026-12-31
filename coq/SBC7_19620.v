(* SBC7_19620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19620_00 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RF_---0LE_1LF0LG_1LG1LB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LF_---0RE_1RF0RG_1RG1RB_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19620_01 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LD1RE_0LE1LB_0RF0LA_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19620_02 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LE_0LA0RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19620_03 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LE_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19620_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_1RD1RB_1RE0LA_1RF1LE_0LA1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_19620_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LA1RE_0LG0LE_1LF---_0RA0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0RA1LE_0RG0RE_1RF---_0LA0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_19620_06 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LD1LF_1RB0RE_1RF0LG_1LE0LA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_0RD1RF_1LB0LE_1LF0RG_1RE0RA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19620_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA---_1LG1RE_0LE0RF_1RB0LD_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA---_1RG1LE_0RE0LF_1LB0RD_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19620_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA0RE_1LF0RC_1LA1LE_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA0LE_1RF0LC_1RA1RE_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LB_0RE0LA_0RC0LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RB_0LE0RA_0LC0RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LB_0RE0LA_1RB0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RB_0LE0RA_1LB0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LB_0RE0LA_1RB0LF_0LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RB_0LE0RA_1LB0RF_0RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_12 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LB_0RE0LA_1RB0LF_0LG---_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RB_0LE0RA_1LB0RF_0RG---_1RE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_13 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_0RC0LF_0LG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_0LC0RF_0RG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19620_14 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
