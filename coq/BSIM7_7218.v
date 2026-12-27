(* BSIM7_7218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27715398874003 ops=20994840 p=10 *)
Lemma bsim_7218_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LD0RG_0LE0LD_1RA1LD_0RE1LC_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20994856). vm_cast_no_check (eq_refl (Some true)). Qed.
