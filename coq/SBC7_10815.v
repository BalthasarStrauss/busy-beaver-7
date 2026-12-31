(* SBC7_10815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10815_00 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1LE_1LE1RA_0LF---_1RB0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10815_01 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1LE_1LE1RA_0LF---_1RC0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10815_02 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1LE_1LE1RA_0LF---_1RG0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10815_03 : ~halts (TM_from_str "1RB1RC_0LA1LG_0RD1RE_1LE1RA_0LF---_1RG0LC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10815_04 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10815_05 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_0LA1LE_1LF---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_0RA1RE_1RF---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10815_06 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_1LF0LE_0RC---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_1RF0RE_0LC---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10815_07 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_1LF0LE_0RC---_1RC1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_1RF0RE_0LC---_1LC1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10815_08 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_1LF1LE_1LF---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_1RF1RE_1RF---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10815_09 : ~halts (TM_from_str "1RB1RC_0LA1LG_1LD0RA_1LF1LE_1LF---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1RD0LA_1RF1RE_1RF---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10815_10 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_1LE0RA_1LF0LE_0LA0LB_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RG_1LD---_1RE0LA_1RF0RE_0RA0RB_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10815_11 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_1LE0RA_1RG0LF_1LE0LD_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10815_12 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_1LE0RA_1RG0LF_1LE0LF_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10815_13 : ~halts (TM_from_str "1RB1RC_0LA1LG_1RD---_1RE1RF_1LF0RF_0RA0LB_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10815_14 : ~halts (TM_from_str "1RB1RC_0LA1RB_0LC0LD_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
