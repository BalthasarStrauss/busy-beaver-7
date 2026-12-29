(* SBC7_675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_675_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LD_1RF1RC_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_675_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LG_1RF1RA_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_675_02 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LG_1RF1RA_0RG0RF_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_675_03 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LG_1RF1RC_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_04 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RA1RD_1LG0RD_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LA1LD_1RG0LD_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RA1RD_1LG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LA1LD_1RG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_06 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RA1RE_1LG0RD_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LA1LE_1RG0LD_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RA1RE_1LG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LA1LE_1RG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RC1RD_1LG0RD_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LC1LD_1RG0LD_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RC0LF_1RA1RD_1LG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LC0RF_1LA1LD_1RG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_675_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RC0LF_1RA1RE_1LG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LC0RF_1LA1LE_1RG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_675_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RE1LF_0RF1RA_0LG0LD_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_675_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0RD_0RE0LE_1LF1RG_1LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_675_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_0LF1RA_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_675_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1LE1LC_1RF0LG_0LF1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
