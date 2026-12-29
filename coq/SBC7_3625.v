(* SBC7_3625.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3625) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3625_00 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1LF_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_3625_01 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RD_0LA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_3625_02 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RD_0LA0RA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3625_03 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RD_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3625_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RE_0LA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3625_05 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RE_0LA0RA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3625_06 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1RE_0LA0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_07 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LB1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RB1RD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_08 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LB1LD_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RB1RD_1LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_09 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LG1LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RG1RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_10 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LG1LD_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RG1RD_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_11 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LG1LD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RG1RD_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_12 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LG1LD_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RG1RD_1LC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3625_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1LE0LA_0LF0LF_1LG1LD_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RG_1RE0RA_0RF0RF_1RG1RD_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_3625_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LG_1RE1RA_1LF1LG_0LA0LC_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
