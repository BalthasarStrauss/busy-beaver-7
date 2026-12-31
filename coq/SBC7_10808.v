(* SBC7_10808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_00 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_01 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF1RG_0RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF1LG_0LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_02 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF1RG_1RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF1LG_1LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_03 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF1RG_1RC1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF1LG_1LC1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10808_04 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RC_1LE1RA_0LF---_0RB0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10808_05 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RC_1LE1RA_0LF---_1RB0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_06 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RC_1LE1RA_0LF---_1RC0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10808_07 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RC_1LE1RA_0LF---_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10808_08 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RG_1LE1RA_0LF---_1RB0LC_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10808_09 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0RG_1LE1RA_0LF---_1RC0LC_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10808_10 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0LF_1LE0RB_1RA0LC_1LG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0RF_1RE0LB_1LA0RC_1RG0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10808_11 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0LF_1LE0RB_1RA0LC_1LG0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0RF_1RE0LB_1LA0RC_1RG0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10808_12 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0LF_1LE1LD_1RA0LC_1LG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0RF_1RE1RD_1LA0RC_1RG0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10808_13 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0LF_1LE1LD_1RA0LC_1LG0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0RF_1RE1RD_1LA0RC_1RG0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10808_14 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
