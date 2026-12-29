(* SBC7_2230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2230_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LC_1RD1RE_1RA0RF_1RE0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2230_01 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LC_1RD1RE_1RA0RF_1RE0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2230_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LC_1RD1RE_1RA0RF_1RE0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2230_03 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LC_1RD1RE_1RA0RF_1RE0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2230_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LE_0RE0LB_1RF---_1LB0RC_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD1RE_0LE0RB_1LF---_1RB0LC_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_2230_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC0RC_0RA0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2230_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC0RF_0RA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2230_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC0RF_0RA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2230_08 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1RF_1RE1LE_0LC0RF_0RA1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_09 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_1LE0LC_1LF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_10 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_1LE0LC_1RF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_11 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LD_1LE1RB_1LF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LD_1LE1RB_1RF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LC_1LF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2230_14 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LC_1RF---_1RB1LF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
