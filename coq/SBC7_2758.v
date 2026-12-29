(* SBC7_2758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2758_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1LE---_1LB0LG_1RB0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0RD_1RE---_1RB0RG_1LB0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2758_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1LE0LA_1LB1LG_1RB0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0RD_1RE0RA_1RB1RG_1LB0LF_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2758_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1RE1LB_0LB---_1RC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2758_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1RE1LB_1LF---_0RA0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2758_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1RE1LB_1LF---_1LB0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_2758_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_1RE1LB_1LF---_1RC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_2758_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2758_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_1RB1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_1LB1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_2758_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB0RD_1RC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB0LD_1LC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_2758_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_0LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_0RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2758_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RB1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LB1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2758_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RB1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LB1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_2758_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RB1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LB1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_2758_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RC1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LC1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_2758_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA1LD_0LE---_1LB1LB_1RC1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA1RD_0RE---_1RB1RB_1LC1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1] 15000%N. Qed.
