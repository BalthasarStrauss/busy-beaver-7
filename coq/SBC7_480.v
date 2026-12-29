(* SBC7_480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_480_00 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_1RD0LF_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_1LD0RF_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_480_01 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_1RD0LF_1LB1LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_1LD0RF_1RB1RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_480_02 : ~halts (TM_from_str "1RB---_0RC1LD_0RD1RG_0LE0LA_1RD0LF_1LB1LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_0LD1LG_0RE0RA_1LD0RF_1RB1RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_480_03 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0LB_0LG0RE_1RF1RE_1LC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0RB_0RG0LE_1LF1LE_1RC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_480_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RD_1LE1RC_1RF1LG_1LE1RF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LD_1RE1LC_1LF1RG_1RE1LF_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_480_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RF_1LE1RD_1LG1LF_0RG0LE_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1RA0LF_1RE1LD_1RG1RF_0LG0RE_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0RF_1RC0LE_1LD0LC_1RG1RB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_07 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RD_0RF0LE_1RB1LE_0RG0RB_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_480_08 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RE_0LG0LE_0RF0LB_0LA0RB_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_09 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_10 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_11 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_12 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD0RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_480_13 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RF_0LE0RB_1RB0LB_0RD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_480_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_0LE0LE_1RE0LF_0LB0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
