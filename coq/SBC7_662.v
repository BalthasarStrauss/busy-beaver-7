(* SBC7_662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_662_00 : ~halts (TM_from_str "1RB---_1LC0RE_0RD1RD_1LF1LB_0LA1RC_1LG1LF_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LD1LD_1RF1RB_0RA1LC_1RG1RF_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_662_01 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_1LE0RB_1RF0LG_0LF1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_662_02 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_1LE0RG_1RF0LG_0LF1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_662_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_1LE1LC_1RF0LG_0LF1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_662_04 : ~halts (TM_from_str "1RB---_1LC0RE_0RE1LD_0LC1LG_1RF0LC_1LC1RC_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LE1RD_0RC1RG_1LF0RC_1RC1LC_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF0LB_1RB1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_06 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF0LB_1RB1RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_662_07 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF0LB_1RB1RF_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_662_08 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF0LB_1RB1RF_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_09 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_0LE0RF_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_10 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_0LE1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_11 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_0LE1RF_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_12 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_0LF1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_662_13 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_1RB1RA_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_662_14 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LE1RF_0LF0LG_0RB0RA_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
