(* SBC7_4002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4002_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE1LA_---0LE_1RF0RE_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4002_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RG1LD_1LA0RE_1RD0RE_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1LG1RD_1RA0LE_1LD0LE_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RA_1LG0RA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LA_1RG0LA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RA_1LG0RE_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LA_1RG0LE_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RA_1LG1LD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LA_1RG1RD_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RE_1LG0RA_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LE_1RG0LA_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RE_1LG0RE_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LE_1RG0LE_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4002_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LC_1RB0RE_1LG1LD_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RC_1LB0LE_1RG1RD_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4002_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LG_1RB0RA_1LG0RA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RG_1LB0LA_1RG0LA_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4002_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LG_1RB0RA_1LG0RE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RG_1LB0LA_1RG0LE_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4002_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LG_1RB0RE_1LG0RA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RG_1LB0LE_1RG0LA_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4002_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LG_1RB0RE_1LG0RE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RG_1LB0LE_1RG0LE_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4002_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LD_1RB1RG_1LD0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RD_1LB1LG_1RD0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4002_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LD_1RB1RG_1LD0RE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA1RD_1LB1LG_1RD0LE_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_4002_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA1LF_1RA0LB_0LG1RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
