(* SBC7_10465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10465_00 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA0LD_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA0RD_0LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10465_01 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA1LD_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA1RD_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10465_02 : ~halts (TM_from_str "1RB1RA_0RC---_0RD1RG_1LD1LE_0LF0LB_0LA1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0LD1LG_1RD1RE_0RF0RB_0RA1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10465_03 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RE_0LE1RG_1RG0LF_1LD0RA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10465_04 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RG_1LE0RA_0LG1RF_0RA0LG_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10465_05 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10465_06 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1LB1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1RB1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10465_07 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1RF1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1LF1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10465_08 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1RF1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1LF1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10465_09 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RF_0LE0RG_1RB1LD_0RD0LA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10465_10 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10465_11 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC0LF_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10465_12 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC1LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10465_13 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC1RD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10465_14 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
