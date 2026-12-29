(* SBC7_7742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7742_00 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD---_0RF0LE_0LG0RC_1LG1LC_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD---_0LF0RE_0RG0LC_1RG1RC_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_7742_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LD_1LG0RE_1RB0RF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RD_1RG0LE_1LB0LF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7742_02 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LC_0RE1RE_0RF0RD_0RG0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7742_03 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LC_0RE1RE_0RF0RD_0RG0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7742_04 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LC_0RE1RE_0RF0RD_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7742_05 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LC_0RF1RE_0RG0RD_0RE0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7742_06 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD0LD_1LE0LA_0RF1RE_1LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD0RD_1RE0RA_0LF1LE_1RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7742_07 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD0RA_1LE0LA_0RF1RE_1LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD0LA_1RE0RA_0LF1LE_1RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7742_08 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LB_1RF0LE_0LC---_1LC0RG_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RB_1LF0RE_0RC---_1RC0LG_1LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7742_09 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LE_1LE1RC_0LB0RF_1LC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RE_1RE1LC_0RB0LF_1RC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7742_10 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LE_1LE1RC_0LB0RF_1RC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RE_1RE1LC_0RB0LF_1LC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7742_11 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LF_0RE1RD_1LB1LE_1LD0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RF_0LE1LD_1RB1RE_1RD0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7742_12 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LF_0RE1RD_1LB1LE_1LD0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RF_0LE1LD_1RB1RE_1RD0RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7742_13 : ~halts (TM_from_str "1RB1LC_1LA1LG_0RD0LF_1LF1LE_1RC---_0LB0RE_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0LD0RF_1RF1RE_1LC---_0RB0LE_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7742_14 : ~halts (TM_from_str "1RB1LC_1LA1LG_1LD---_0RE0LF_1LF1RD_0LB0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_1RD---_0LE0RF_1RF1LD_0RB0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
