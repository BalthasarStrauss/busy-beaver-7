(* SBC7_1951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_1951_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LB0RD_1LE1RG_0LF0RE_0LA0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1951_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RA_1LE1LE_0LG0RF_---0LC_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1951_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RA_1LE1LE_0LG1RF_---1LC_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_1951_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0RF_1LE---_0LA0LB_1RB0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0LF_1RE---_0RA0RB_1LB0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC0RG_1RF---_1LA1RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1951_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LA1RG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RA_1RF---_1LG1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RG_1RF---_1LA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1951_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_0RC1RG_1RF---_1LG1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
