(* BSIM7_7696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94875926138708 ops=28154983 p=12 *)
Lemma bsim_7696_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LF1LD_1RE1LC_---0RF_0RG0LC_1LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28154999). vm_cast_no_check (eq_refl (Some true)). Qed.
