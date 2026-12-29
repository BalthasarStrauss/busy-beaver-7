(* SBC7_5615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5615_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_0LG0RD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_0RG0LD_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_0LG1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_0RG1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_1LG0RA_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_1RG0LA_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_1LG0RD_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_1RG0LD_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD0LC_1RE0LF_---0RA_1LG1LC_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD0RC_1LE0RF_---0LA_1RG1RC_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5615_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RA0RF_1RG1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5615_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RA0RF_1RG1RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5615_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_1LD0RF_1RG1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5615_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_1LD0RF_1RG1RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5615_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1RD_1RB1LE_0LB0LF_1LG---_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD1LD_1LB1RE_0RB0RF_1RG---_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5615_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE0RD_0RF1LE_1RF0LG_0LC0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5615_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE0RD_0RF1LE_1RF0LG_1LC0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_5615_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LE1LD_0RB1LA_0LF---_1LG1LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RE1RD_0LB1RA_0RF---_1RG1RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5615_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF0RD_1RB1LE_0LC0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF0LD_1LB1RE_0RC0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
