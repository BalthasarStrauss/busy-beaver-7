(* BSIM7_3234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45351536976476 ops=27540036 p=9 *)
Lemma bsim_3234_00 : halts (TM_from_str "1RB0RE_0RC1RG_1LC1RD_1RE1LD_1RF0LE_0RA0LF_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27540052). vm_cast_no_check (eq_refl (Some true)). Qed.
