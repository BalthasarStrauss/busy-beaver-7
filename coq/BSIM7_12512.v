(* BSIM7_12512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39951603142711 ops=30305999 p=12 *)
Lemma bsim_12512_00 : halts (TM_from_str "1RB1LF_1RC1RD_0RD0LE_1LE0RG_0LA1RA_---0LD_1LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306015). vm_cast_no_check (eq_refl (Some true)). Qed.
