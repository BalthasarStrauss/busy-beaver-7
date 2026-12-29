(* SBC7_7406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE0RG_1RB0RF_0RB1RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE1RG_1RB0RF_0RB0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE1RG_1RB0RF_0RB1LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LA_1RE1RG_1RB0RF_0RB1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7406_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD0LB_1RE1LF_0RF---_1LB0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD0RB_1LE1RF_0LF---_1RB0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LA_1RA1RE_0RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LA_1RA1RE_1RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LA_1RA1RE_1RG0RF_1RD0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LC_1RA1RE_0RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7406_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LC_1RA1RE_1RG0RF_1RD0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7406_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LG_0RE0LF_1RF---_0RB1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD1RG_0LE0RF_1LF---_0LB1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7406_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_0LD1LG_0RE0LF_1RF---_0RB1LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0RD1RG_0LE0RF_1LF---_0LB1RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7406_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB0RA_0RE0RG_0LF1RA_1LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
