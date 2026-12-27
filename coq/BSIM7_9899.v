(* BSIM7_9899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107393686390 ops=43274946 p=12 *)
Lemma bsim_9899_00 : halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1RC0RE_1RG1LF_1RD0RA_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43274962). vm_cast_no_check (eq_refl (Some true)). Qed.
