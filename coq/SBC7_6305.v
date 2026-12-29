(* SBC7_6305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6305_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_0RG1RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6305_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_0RG1RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6305_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_1RG1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=010 d1a=- *)
Lemma sbc7_6305_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_1RG1RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6305_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1RG_1RA0LB_0LE---_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6305_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1RG_1RA0LB_0LE---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6305_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1RG_1RA0LB_0LE---_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6305_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA1LG_0RA0RF_0LC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA1RG_0LA0LF_0RC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6305_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA1LG_0RA0RF_0LC1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA1RG_0LA0LF_0RC1LB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6305_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA1LG_0RA1LE_0LC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA1RG_0LA1RE_0RC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6305_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA1LG_0RA1LE_0LC1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA1RG_0LA1RE_0RC1LB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6305_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LA1LG_1RC0RF_0LC1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RA1RG_1LC0LF_0RC1LB_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6305_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LC_1RB0LA_0RG1RA_0LB0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6305_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LC_1RB0LA_0RG1RA_1LE0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6305_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LC_1RB0LA_1RG1RA_0LB0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
