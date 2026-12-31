(* SBC7_9822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=101010 d1a=10101 *)
Lemma sbc7_9822_00 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RC_1LE0RA_0LA0LD_0LG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LC_1RE0LA_0RA0RD_0RG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_9822_01 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RE_1LD0LE_0LA1RB_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LE_1RD0RE_0RA1LB_1RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_9822_02 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RE_1LD0LE_0LA1RB_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LE_1RD0RE_0RA1LB_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_03 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_0RE0LA_1LC---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_04 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_0RE1LF_1LA---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_05 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_0RE1LF_1LA---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9822_06 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_0RE1RF_1LA---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_07 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_0RE1RF_1LA---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_08 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1LE1LF_0RD1RE_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_09 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1LE1RF_0LA0LE_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_10 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1LE1RF_0LA0LF_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_11 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1RE0LA_0LA---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_12 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1RE0LA_0LA---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_13 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1RE0LA_0LA0RB_0LA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9822_14 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD1RG_1RE0LE_0LA1LE_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
