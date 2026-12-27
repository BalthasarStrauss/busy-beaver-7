(* BSIM7_4063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91283052829619 ops=26361798 p=8 *)
Lemma bsim_4063_00 : halts (TM_from_str "1RB1LC_1LA---_0RD1RC_1LG1RE_1RA0RF_0RE1LD_1LE0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26361814). vm_cast_no_check (eq_refl (Some true)). Qed.
