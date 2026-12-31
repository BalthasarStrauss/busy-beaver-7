(* SBC7_8371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_00 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_0RC0LF_0LG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_0LC0RF_0RG---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_0RG0LF_0LG---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_0LG0RF_0RG---_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_02 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_0RG0LF_0LG---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_0LG0RF_0RG---_1RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_03 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8371_05 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RE0LA_1RB0LF_0LG---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LE0RA_1LB0RF_0RG---_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8371_06 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB0LE_0LF1LE_0LA0RG_1RC0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB0RE_0RF1RE_0RA0LG_1LC0RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8371_07 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB0RG_1LF0RE_1LA0RF_0LA0LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB0LG_1RF0LE_1RA0LF_0RA0RF_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8371_08 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB0RG_1LF0RE_1LA0RF_0LA0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB0LG_1RF0LE_1RA0LF_0RA0RF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8371_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8371_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RF_1RE0LD_0LA0RB_0RE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8371_11 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_8371_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_0LF1LA_1LG0RB_1RA0LA_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_8371_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_0LF1LA_1RG0RB_1RA0LB_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00 d1=11 d1a=1 *)
Lemma sbc7_8371_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA---_0LF1LA_1RG0RB_1RA0LB_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;1] [1;1] [1] [0] 15000%N. Qed.
