(* SBC7_1952.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1952) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB0RG_1RF---_1LA1RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1952_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LA1RG_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LG1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RA_1RF---_1LG1RG_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RG_1RF---_1LA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1952_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LA_1RB1RG_1RF---_1LG1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_1952_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LG_1LA0LB_1LD0LF_0RD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RG_1RA0RB_1RD0RF_0LD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1952_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LG_1LA1LD_1LD0LF_0RD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RG_1RA1RD_1RD0RF_0LD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1952_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LG_1LA1LD_1RD0LF_0RD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RG_1RA1RD_1LD0RF_0LD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
