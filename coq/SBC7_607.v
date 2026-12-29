(* SBC7_607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_00 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA0LC_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA0RC_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_01 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA0LF_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA0RF_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_02 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA0RF_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA0LF_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1LA_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1RA_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1LD_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1RD_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1LF_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1RF_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_06 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1RB_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1LB_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1RC_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1LC_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA1RF_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA1LF_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_607_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_1RC0LA_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_1LC0RA_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_607_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1LD_1RE0LF_1RF0RE_1LG0RD_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001101 d1=000101 d1a=- *)
Lemma sbc7_607_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1RD_1RA1LE_1RC0RE_1RC0LG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF1LD_1LA1RE_1LC0LE_1LC0RG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1;0;1] [0;0;0;1;0;1] [1;1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_607_12 : ~halts (TM_from_str "1RB---_1LC0LF_1LG1RD_1LE0LD_1LA0LB_1RG0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RG1LD_1RE0RD_1RA0RB_1LG0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_607_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RB0RD_0RE1RD_1LE1LB_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LB0LD_0LE1LD_1RE1RB_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_607_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RC0RD_1RF1LE_0LB0RC_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
