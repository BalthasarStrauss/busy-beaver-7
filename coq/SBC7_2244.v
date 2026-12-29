(* SBC7_2244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_00 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_01 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_02 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_03 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RF1LG_1RB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LF1RG_1LB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_04 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RF1LG_1RB---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LF1RG_1LB---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_05 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RF1LC_1RF1LG_0RG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LF1RC_1LF1RG_0LG---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_06 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LF0RD_1RA0LE_0RB---_1RA1LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RF0LD_1LA0RE_0LB---_1LA1RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_07 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LF0RD_1RA1LE_0LF---_1RA1LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RF0LD_1LA1RE_0RF---_1LA1RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2244_08 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LF0RD_1RA1LE_0LF---_1RA1LG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RF0LD_1LA1RE_0RF---_1LA1RG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2244_09 : ~halts (TM_from_str "1RB0LC_1LC0LC_1LE0RD_1RF0LC_1LD0LG_1LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_1RE0LD_1LF0RC_1RD0RG_1RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_2244_10 : ~halts (TM_from_str "1RB0LC_1LC0LC_1LE0RD_1RF1LC_1RF1LG_---0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_1RE0LD_1LF1RC_1LF1RG_---0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2244_11 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LC_0RE1RD_1RF---_1RG0RD_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2244_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LC_1RF1RE_0RD---_1RG0RE_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2244_13 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RE1RB_0RA1LB_1RF1RE_0RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2244_14 : ~halts (TM_from_str "1RB0LC_1LC0LE_---0LD_1RA0LA_1RF0RE_0RG1RD_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
