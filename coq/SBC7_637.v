(* SBC7_637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0LE1RA_1LC1RG_0RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_01 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0LE1RA_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_02 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0LE1RA_1LG1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_03 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1LF_1LC1RG_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_04 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0LG1RG_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_05 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0LG1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_1LC1RG_0RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_1LC1RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_1RB1RA_1LF1RG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RD1RF_1RB0LG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RD1RF_1RB0RA_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RD1RF_1RB0RA_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_12 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RD1RF_1RB0RF_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_13 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RF1RA_0RA0LG_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_637_14 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LG_1RF1RA_0RA0RA_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
